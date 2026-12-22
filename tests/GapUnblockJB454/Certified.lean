import GapUnblockJB454.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB454.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB454 "article.tex" using GapUnblockJB454.Proofs
