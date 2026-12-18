import GapUnblockJB283.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB283.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB283 "article.tex" using GapUnblockJB283.Proofs
