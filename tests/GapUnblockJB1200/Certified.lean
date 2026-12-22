import GapUnblockJB1200.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1200.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1200 "article.tex" using GapUnblockJB1200.Proofs
