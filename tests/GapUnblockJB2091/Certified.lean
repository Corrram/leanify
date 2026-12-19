import GapUnblockJB2091.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2091.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2091 "article.tex" using GapUnblockJB2091.Proofs
