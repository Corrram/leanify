import GapUnblockJB884.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB884.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB884 "article.tex" using GapUnblockJB884.Proofs
