import GapUnblockJB76.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB76.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB76 "article.tex" using GapUnblockJB76.Proofs
