import GapUnblockJB1725.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1725.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1725 "article.tex" using GapUnblockJB1725.Proofs
