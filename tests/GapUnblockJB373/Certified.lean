import GapUnblockJB373.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB373.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB373 "article.tex" using GapUnblockJB373.Proofs
