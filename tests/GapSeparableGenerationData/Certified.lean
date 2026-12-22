import GapSeparableGenerationData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSeparableGenerationData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSeparableGenerationData "article.tex" using GapSeparableGenerationData.Proofs
