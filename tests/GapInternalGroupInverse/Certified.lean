import GapInternalGroupInverse.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInternalGroupInverse.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInternalGroupInverse "article.tex" using GapInternalGroupInverse.Proofs
