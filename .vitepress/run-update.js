#!/usr/bin/env node
/**
 * Upgrade every dependency in package.json whose specifier starts with "^" to
 * the registry's "latest" version, using one real pnpm subprocess per
 * dependency:
 *
 *   dependencies / optionalDependencies:  pnpm up <name> --latest
 *   devDependencies:                      pnpm up -D <name> --latest
 *
 * - Exact pins (e.g. "2.1.302", "2.0.0-alpha.21") and other non-^ ranges are
 *   never touched.
 * - Each upgrade runs in its own subprocess, so one failure is reported and
 *   does not abort the remaining dependencies.
 * - pnpm inherits this process's environment and ~/.npmrc unchanged, including
 *   minimumReleaseAge. "latest" releases that are not old enough are skipped
 *   by pnpm (it exits 0 and leaves the specifier unchanged); the summary lists
 *   them as unchanged. To opt out of the age gate for one run, run:
 *     npm_config_minimum_release_age=0 pnpm run deps:update
 * - After the upgrades, the `vite` specifier in package.json is mirrored into
 *   pnpm-workspace.yaml's `overrides.vite`, so the two never need to be synced
 *   by hand. Because pnpm records overrides in pnpm-lock.yaml, this happens
 *   before the lockfile sync/verification below.
 * - When any specifier (or overrides.vite above) changes, the lockfile is
 *   synchronized with --no-frozen-lockfile (this also re-normalizes importer
 *   specifiers for packages overridden in pnpm-workspace.yaml) and then
 *   verified with --frozen-lockfile --lockfile-only.
 *
 * Usage: pnpm run deps:update
 */
import { readFile, writeFile } from 'node:fs/promises'
import { spawnSync } from 'node:child_process'
import path from 'node:path'
import { fileURLToPath } from 'node:url'

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..')
const pkgFile = path.join(root, 'package.json')
const workspaceFile = path.join(root, 'pnpm-workspace.yaml')
const SECTIONS = ['dependencies', 'devDependencies', 'optionalDependencies']

async function readPkg() {
    return JSON.parse(await readFile(pkgFile, 'utf8'))
}

function runPnpm(args) {
    return spawnSync('pnpm', args, {
        cwd: root,
        stdio: 'inherit',
        env: process.env,
        shell: process.platform === 'win32',
    })
}

function failureDetail(res) {
    if (res.error) return res.error.message
    return `exit ${res.status}`
}

const pkg = await readPkg()
const targets = []
const skipped = []
for (const section of SECTIONS) {
    for (const [name, spec] of Object.entries(pkg[section] ?? {})) {
        if (typeof spec === 'string' && spec.startsWith('^')) {
            targets.push({ section, name, spec })
        } else {
            skipped.push(`${section}/${name}`)
        }
    }
}

if (skipped.length > 0) {
    console.log(`Skipping non-caret specifiers: ${skipped.join(', ')}`)
}
if (targets.length === 0) {
    console.log('No caret (^) dependencies to update.')
}

const failures = []
const unchanged = []
let changed = 0

for (const { section, name, spec } of targets) {
    const args =
        section === 'devDependencies'
            ? ['up', '-D', name, '--latest']
            : ['up', name, '--latest']

    console.log(`\n=== ${section}/${name}: pnpm ${args.join(' ')} ===`)
    const res = runPnpm(args)
    if (res.error || res.status !== 0) {
        const detail = failureDetail(res)
        console.error(`Failed to upgrade ${section}/${name}: ${detail}`)
        failures.push(`${section}/${name} (${detail})`)
        continue
    }

    const afterPkg = await readPkg()
    const after = afterPkg[section]?.[name]
    if (after !== spec) {
        changed++
        console.log(`Updated ${section}/${name}: ${spec} -> ${after}`)
    } else {
        unchanged.push(`${section}/${name}@${after}`)
        console.log(`Unchanged ${section}/${name}: ${spec}`)
    }
}

let viteOverrideChanged = false
try {
    viteOverrideChanged = await syncViteOverride()
} catch (err) {
    const detail = err instanceof Error ? err.message : String(err)
    console.error(`Failed to sync pnpm-workspace.yaml overrides.vite: ${detail}`)
    failures.push(`vite override sync (${detail})`)
}

if (changed > 0 || viteOverrideChanged) {
    console.log('\n=== Syncing lockfile: pnpm install --no-frozen-lockfile --lockfile-only ===')
    const sync = runPnpm(['install', '--no-frozen-lockfile', '--lockfile-only'])
    if (sync.error || sync.status !== 0) {
        failures.push(`lockfile sync (${failureDetail(sync)})`)
    }
}

console.log('\n=== Verifying lockfile: pnpm install --frozen-lockfile --lockfile-only ===')
const frozen = runPnpm(['install', '--frozen-lockfile', '--lockfile-only'])
if (frozen.error || frozen.status !== 0) {
    failures.push(`frozen lockfile check (${failureDetail(frozen)})`)
}

console.log('\nSummary:')
console.log(`  updated: ${changed} target(s)`)
console.log(
    `  unchanged: ${unchanged.length} target(s)${unchanged.length ? ` (${unchanged.join(', ')})` : ''}`
)
console.log('  (unchanged targets are already latest, or skipped by pnpm minimumReleaseAge)')
if (failures.length > 0) {
    console.error(`  failed: ${failures.join('; ')}`)
    process.exit(1)
}
console.log('Done.')

/**
 * Mirror the `vite` specifier from package.json into pnpm-workspace.yaml's
 * `overrides.vite` so the override never needs to be kept in sync by hand.
 * Returns true when pnpm-workspace.yaml was changed (which also requires the
 * lockfile to be re-synced).
 */
async function syncViteOverride() {
    const currentPkg = await readPkg()
    let viteSpec = null
    for (const section of SECTIONS) {
        if (typeof currentPkg[section]?.vite === 'string') {
            viteSpec = currentPkg[section].vite
            break
        }
    }
    if (viteSpec === null) {
        console.log('\nSkipping pnpm-workspace.yaml overrides.vite sync: package.json has no vite dependency.')
        return false
    }

    const text = await readFile(workspaceFile, 'utf8')
    const next = withViteOverride(text, viteSpec)
    if (next === text) {
        console.log(`\npnpm-workspace.yaml overrides.vite already matches package.json (${viteSpec}).`)
        return false
    }

    await writeFile(workspaceFile, next, 'utf8')
    console.log(`\nSynced pnpm-workspace.yaml overrides.vite -> ${viteSpec}`)
    return true
}

/**
 * Set `overrides.vite` in a pnpm-workspace.yaml text while preserving the rest
 * of the document: only the vite value (and any inline comment after it) is
 * rewritten; comments, key order and indentation elsewhere are left untouched.
 */
function withViteOverride(text, spec) {
    const bom = text.startsWith('\uFEFF') ? '\uFEFF' : ''
    const body = bom ? text.slice(1) : text
    const eol = body.includes('\r\n') ? '\r\n' : '\n'
    const lines = body.split(eol)
    const indentOf = (line) => /^[ \t]*/.exec(line)[0]
    const isCommentOrBlank = (line) => /^[ \t]*(?:#.*)?$/.test(line)
    const overridesKey = /^((?:overrides|'overrides'|"overrides")[ \t]*:)[ \t]*(.*)$/

    let start = -1
    for (let i = 0; i < lines.length; i++) {
        const key = overridesKey.exec(lines[i])
        if (!key) continue
        const rest = key[2]
        if (rest === '' || rest.startsWith('#')) {
            start = i
            break
        }
        const empty = /^(?:\{[ \t]*\}|\[[ \t]*\]|~|null|Null|NULL)[ \t]*(#.*)?$/.exec(rest)
        if (empty) {
            lines[i] = `${key[1]}${empty[1] ? ` ${empty[1]}` : ''}`
            start = i
            break
        }
        if (/^&[A-Za-z0-9_-]+[ \t]*(?:#.*)?$/.test(rest)) {
            start = i
            break
        }
    }

    if (start === -1) {
        if (lines.some((line) => overridesKey.test(line))) {
            throw new Error(
                'pnpm-workspace.yaml has an inline overrides mapping; expected a block mapping so overrides.vite can be synced'
            )
        }
        while (lines.length > 0 && lines[lines.length - 1] === '') lines.pop()
        const endMarker = lines.lastIndexOf('...')
        const contentLines = endMarker === -1 ? lines : lines.slice(0, endMarker)
        const hasContent = contentLines.some((line) => line.trim() !== '')
        if (endMarker !== -1) {
            lines.splice(endMarker, 0, ...(hasContent ? [''] : []), 'overrides:', `  vite: ${yamlScalar(spec)}`)
        } else {
            if (hasContent) lines.push('')
            lines.push('overrides:', `  vite: ${yamlScalar(spec)}`)
        }
        lines.push('')
        return bom + lines.join(eol)
    }

    let end = start
    let childIndent = null
    for (let i = start + 1; i < lines.length; i++) {
        const line = lines[i]
        if (/^[ \t]+\S/.test(line)) {
            if (childIndent === null && !/^[ \t]*#/.test(line)) {
                childIndent = indentOf(line)
            }
            end = i
        } else if (!isCommentOrBlank(line)) {
            break
        }
    }

    const indent = childIndent ?? '  '
    for (let i = start + 1; i <= end; i++) {
        if (indentOf(lines[i]) !== indent) continue
        const match = /^([ \t]+)((?:vite|'vite'|"vite")[ \t]*:)(.*)$/.exec(lines[i])
        if (!match) continue

        lines[i] = `${match[1]}${match[2]}${viteValue(match[3], spec)}`
        return bom + lines.join(eol)
    }

    lines.splice(end + 1, 0, `${indent}vite: ${yamlScalar(spec)}`)
    return bom + lines.join(eol)
}

/**
 * Rewrite the part of a `vite:` line after the colon. Keeps the existing quote
 * style when the old value was quoted and preserves any inline comment.
 */
function viteValue(rest, spec) {
    const lead = /^[ \t]*/.exec(rest)[0]
    const body = rest.slice(lead.length)
    const gap = lead || ' '
    if (body === '') return `${gap}${yamlScalar(spec)}`
    if (body.startsWith('#')) return `${gap}${yamlScalar(spec)} ${body}`

    const quote = body[0]
    if (quote === "'" || quote === '"') {
        let i = 1
        while (i < body.length) {
            if (quote === '"' && body[i] === '\\') {
                i += 2
            } else if (quote === "'" && body[i] === "'" && body[i + 1] === "'") {
                i += 2
            } else if (body[i] === quote) {
                const escaped =
                    quote === "'"
                        ? spec.replaceAll("'", "''")
                        : spec.replaceAll('\\', '\\\\').replaceAll('"', '\\"')
                return `${gap}${quote}${escaped}${quote}${body.slice(i + 1)}`
            } else {
                i++
            }
        }
    }

    const commentAt = /[ \t]+#/.exec(body)
    const trailing = commentAt ? body.slice(commentAt.index) : /[ \t]*$/.exec(body)[0]
    return `${gap}${yamlScalar(spec)}${trailing}`
}

/** Render a version specifier as a YAML scalar, quoting it only when needed. */
function yamlScalar(spec) {
    const plain =
        /^(?:\d+\.\d+\.\d+(?:[-+][0-9A-Za-z.-]+)?|[A-Za-z][A-Za-z0-9._+~-]*|\^[0-9][0-9A-Za-z._+-]*)$/.test(
            spec
        ) && !/^(?:true|false|null|yes|no|on|off)$/i.test(spec)
    if (plain) return spec
    return `'${spec.replaceAll("'", "''")}'`
}
