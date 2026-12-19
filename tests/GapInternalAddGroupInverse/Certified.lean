import GapInternalAddGroupInverse.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInternalAddGroupInverse.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInternalAddGroupInverse "article.tex" using GapInternalAddGroupInverse.Proofs
