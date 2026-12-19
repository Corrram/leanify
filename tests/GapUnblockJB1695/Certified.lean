import GapUnblockJB1695.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1695.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1695 "article.tex" using GapUnblockJB1695.Proofs
