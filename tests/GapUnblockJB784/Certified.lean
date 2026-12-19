import GapUnblockJB784.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB784.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB784 "article.tex" using GapUnblockJB784.Proofs
