import GapUnblockJB675.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB675.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB675 "article.tex" using GapUnblockJB675.Proofs
