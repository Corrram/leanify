import GapUnblockJB832.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB832.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB832 "article.tex" using GapUnblockJB832.Proofs
