import GapUnblockJB846.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB846.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB846 "article.tex" using GapUnblockJB846.Proofs
