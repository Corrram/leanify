import GapUnblockJB1570.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1570.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1570 "article.tex" using GapUnblockJB1570.Proofs
