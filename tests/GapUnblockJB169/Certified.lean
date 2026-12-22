import GapUnblockJB169.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB169.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB169 "article.tex" using GapUnblockJB169.Proofs
