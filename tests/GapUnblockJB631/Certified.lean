import GapUnblockJB631.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB631.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB631 "article.tex" using GapUnblockJB631.Proofs
