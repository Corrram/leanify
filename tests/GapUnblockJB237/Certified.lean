import GapUnblockJB237.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB237.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB237 "article.tex" using GapUnblockJB237.Proofs
