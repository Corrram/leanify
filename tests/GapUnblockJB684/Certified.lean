import GapUnblockJB684.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB684.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB684 "article.tex" using GapUnblockJB684.Proofs
