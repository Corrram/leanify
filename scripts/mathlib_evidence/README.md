# Statement evidence from built certificates

Run from the repository root with its configured Lean version. The scanner reads existing build products. It does not rebuild or recertify articles.

```powershell
python -B scripts/mathlib_evidence/scan.py --include-examples --results-only --out .mathlib-gap/evidence
python -B scripts/mathlib_evidence/verify.py .mathlib-gap/evidence
```

If an article was built directly with Lean, `--article-build PATH` prefers its complete certificate in that trusted local output directory. Model modules still come from the project build. Use the same toolchain and model for both.

The standard input inventory is `.mathlib-gap/mathlib.jsonl`. Pass `--inventory path` for JSONL objects with a `name` field or a UTF-8 TSV with exact declaration names in its first column. Use a fresh directory under `.mathlib-gap` for each output. The options `--pattern Gap*`, `--limit 50`, `--batch 48` and `--mib 192` allow smaller runs. Only one Lean worker runs at a time. Each process exits after one batch and releases its mapped regions. The MiB cap is a bound on the input files in a batch, excluding a single larger article, and does not limit resident memory. The model scan is one separate process.

## Checking several independent articles together

For trusted Gap fixtures with the standard imports, build `LeanifyNative:shared`,
`Leanify.Certify` and `Leanify.Library.TypesModel` first. Run this from the
repository root, choosing an unused output name for every batch.

```powershell
python -B scripts/certify_batch.py .mathlib-gap/batches/PackExample.lean GapAbelianArrowOpOp GapAbelianArrowOpUnop
python -B scripts/mathlib_evidence/scan.py --batch-build .mathlib-gap/batches --results-only --out .mathlib-gap/batch-evidence
python -B scripts/mathlib_evidence/verify.py .mathlib-gap/batch-evidence
```

Each article runs the four stages in order, in its own section and namespace.
All articles share the import environment, so use only independent fixtures.
The commands write the usual reports next to each article. Wait for all builds
to finish before scanning. A failed batch may have written partial reports.
Only a successful Lean exit produces a `.ok` list. The reader reconstructs
the batch from the current source files, checks it against the saved source
and checks the order of the source, module and list timestamps. It rejects
duplicate entries. For each listed article the same pin, certificate, theorem
and claim checks run on declarations in that module. A batch does not test
whether each file builds with just its declared imports. CI still does that.

## Files

* `samples.tsv` contains one exact inventory name per line with a sample article path and zero-based claim index. Names with a direct occurrence take priority, then shorter paths and then the first encountered witness. The sample columns are `name`, `article` and `claim`.
* `direct.tsv` restricts the samples to constants that occur literally in the serialized expression of a verified claim. Use this file when no definition unfolding is desired. The flag `--direct-only` skips loading all model definitions.
* `statements.tsv` restricts the roots to report claims with role `statement`, excluding proof-step statements. This filter can choose a different example for a name. The flag `--results-only` applies this restriction to the entire run.
* `frontier.tsv` and `statement-frontier.tsv` retain the corresponding referenced names before matching the inventory. They include Lean and dependency names, so always intersect these files with the desired Mathlib inventory.
* `paths.tsv` gives the chain of reached definitions for each frontier sample. An empty chain means the name occurs directly in the claim expression.
* `claims.tsv` records every checked root and its report role and pin. `articles.tsv` records accepted pins and explicit skips. `metadata.json` records scope, inventory fingerprint, totals and toolchain. The verifier checks sample indices, subset relations and refusal of a wrong embedded hash, an absent theorem and an incorrect namespace.

## What counts

The test scope comprises each `tests/*/Certified.lean`, plus `examples/*/Certified.lean` when requested. In a standard per-file build a directory must have `article.tex`, `article.leanify.json`, the standard `Compiled.lean` command, and built `Compiled`, `Article`, `Proofs` and `Certified` modules whose timestamps are in dependency order. A skip is explicit. The source pin is the FNV-1a hash of the UTF-8 bytes after CRLF normalization, checked against the report, the source command, and the compiled string declaration `Foo.sourceHash`.

The report's verified list selects candidates. The reader requires an actual `Foo.certificate` declaration and a theorem `Foo.verifiedK` whose type is exactly `Foo.meaningfulK ∧ Foo.claimK`. It reads only the proposition defining `Foo.claimK`. It never uses the theorem's proof, the certificate proof, `Proofs.olean` contents, `meaningfulK`, or the report's pretty-printed Lean text as evidence. A failed check rejects the whole article. The report's `refuted` Boolean marks some proof steps under hypotheses intended for contradiction. Their verified implications count when the theorem and report agree. The optional `--strict-refuted` rejects those articles altogether. Existing certificates may report companion proofs or quoted premises, so verification here does not assert derivation exclusively from printed steps.

For expanded samples, each root's referenced constants are followed through its report-named article definitions and reached Leanify definitions in built `Leanify/Library/*Model.olean` modules, the `TypesModel/` submodules and `TypesConstructions.olean`. The walk follows expression bodies, skips theorem bodies and declaration signatures, and stops at external constants. It does not traverse the vocabulary registry, the whole article model or Mathlib implementations. This is a syntactic measure. Implicit instances, coercions and proof arguments present in the statement expression count. A reference does not demonstrate a particular mathematical use of that constant. A missing row does not establish missing support. Opaque wrappers, custom models, omitted builds and nonstandard layouts can hide references. The artifact timestamps and pins cannot establish full dependency freshness. Use a clean complete build for a release snapshot. Read only trusted local Lean artifacts with the project's toolchain.
