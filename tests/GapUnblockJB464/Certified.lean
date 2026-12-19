import GapUnblockJB464.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB464.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB464 "article.tex" using GapUnblockJB464.Proofs
