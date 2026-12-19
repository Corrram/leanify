import GapMonoOverFactorizations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonoOverFactorizations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonoOverFactorizations "article.tex" using GapMonoOverFactorizations.Proofs
