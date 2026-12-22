import GapUnblockJB229.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB229.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB229 "article.tex" using GapUnblockJB229.Proofs
