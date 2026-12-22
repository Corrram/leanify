import GapUnblockJB1812.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1812.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1812 "article.tex" using GapUnblockJB1812.Proofs
