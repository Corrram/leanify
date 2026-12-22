import GapUnblockJB539.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB539.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB539 "article.tex" using GapUnblockJB539.Proofs
