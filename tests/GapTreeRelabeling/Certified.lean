import GapTreeRelabeling.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTreeRelabeling.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTreeRelabeling "article.tex" using GapTreeRelabeling.Proofs
