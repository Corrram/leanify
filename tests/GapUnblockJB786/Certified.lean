import GapUnblockJB786.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB786.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB786 "article.tex" using GapUnblockJB786.Proofs
