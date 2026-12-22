import GapUnblockJB1430.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1430.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1430 "article.tex" using GapUnblockJB1430.Proofs
