import GapUnblockJB66.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB66.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB66 "article.tex" using GapUnblockJB66.Proofs
