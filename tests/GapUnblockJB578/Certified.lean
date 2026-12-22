import GapUnblockJB578.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB578.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB578 "article.tex" using GapUnblockJB578.Proofs
