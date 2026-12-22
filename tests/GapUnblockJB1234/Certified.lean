import GapUnblockJB1234.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1234.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1234 "article.tex" using GapUnblockJB1234.Proofs
