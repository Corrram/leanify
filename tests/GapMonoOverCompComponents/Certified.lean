import GapMonoOverCompComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonoOverCompComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonoOverCompComponents "article.tex" using GapMonoOverCompComponents.Proofs
