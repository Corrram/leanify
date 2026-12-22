import GapUnblockJB484.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB484.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB484 "article.tex" using GapUnblockJB484.Proofs
