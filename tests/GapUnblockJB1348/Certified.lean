import GapUnblockJB1348.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1348.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1348 "article.tex" using GapUnblockJB1348.Proofs
