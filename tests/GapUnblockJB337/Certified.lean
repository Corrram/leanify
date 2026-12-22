import GapUnblockJB337.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB337.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB337 "article.tex" using GapUnblockJB337.Proofs
