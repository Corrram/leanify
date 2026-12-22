import GapUnblockJB1370.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1370.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1370 "article.tex" using GapUnblockJB1370.Proofs
