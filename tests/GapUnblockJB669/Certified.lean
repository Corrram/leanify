import GapUnblockJB669.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB669.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB669 "article.tex" using GapUnblockJB669.Proofs
