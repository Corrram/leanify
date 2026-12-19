import GapUnblockJB1740.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1740.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1740 "article.tex" using GapUnblockJB1740.Proofs
