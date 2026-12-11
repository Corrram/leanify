import GapGroups.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGroups.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGroups "article.tex" using GapGroups.Proofs
