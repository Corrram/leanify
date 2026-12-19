import GapUnblockJB837.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB837.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB837 "article.tex" using GapUnblockJB837.Proofs
