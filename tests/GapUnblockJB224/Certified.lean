import GapUnblockJB224.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB224.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB224 "article.tex" using GapUnblockJB224.Proofs
