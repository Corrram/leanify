import GapUnblockJB370.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB370.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB370 "article.tex" using GapUnblockJB370.Proofs
