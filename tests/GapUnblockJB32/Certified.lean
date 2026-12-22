import GapUnblockJB32.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB32.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB32 "article.tex" using GapUnblockJB32.Proofs
