import GapUnblockJB459.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB459.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB459 "article.tex" using GapUnblockJB459.Proofs
