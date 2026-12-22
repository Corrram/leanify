import GapUnblockJB45.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB45.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB45 "article.tex" using GapUnblockJB45.Proofs
