import GapUnblockJB466.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB466.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB466 "article.tex" using GapUnblockJB466.Proofs
