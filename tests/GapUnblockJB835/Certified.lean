import GapUnblockJB835.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB835.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB835 "article.tex" using GapUnblockJB835.Proofs
