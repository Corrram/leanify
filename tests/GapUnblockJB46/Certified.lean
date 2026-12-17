import GapUnblockJB46.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB46.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB46 "article.tex" using GapUnblockJB46.Proofs
