import GapUnblockJB470.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB470.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB470 "article.tex" using GapUnblockJB470.Proofs
