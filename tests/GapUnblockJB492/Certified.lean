import GapUnblockJB492.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB492.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB492 "article.tex" using GapUnblockJB492.Proofs
