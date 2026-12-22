import GapUnblockJB597.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB597.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB597 "article.tex" using GapUnblockJB597.Proofs
