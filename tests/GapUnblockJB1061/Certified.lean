import GapUnblockJB1061.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1061.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1061 "article.tex" using GapUnblockJB1061.Proofs
