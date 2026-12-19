import GapUnblockJB461.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB461.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB461 "article.tex" using GapUnblockJB461.Proofs
