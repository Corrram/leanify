import GapUnblockJB557.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB557.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB557 "article.tex" using GapUnblockJB557.Proofs
