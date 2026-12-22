import GapUnblockJB698.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB698.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB698 "article.tex" using GapUnblockJB698.Proofs
