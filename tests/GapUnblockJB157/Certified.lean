import GapUnblockJB157.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB157.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB157 "article.tex" using GapUnblockJB157.Proofs
