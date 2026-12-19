import GapUnblockJB606.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB606.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB606 "article.tex" using GapUnblockJB606.Proofs
